-- Prove2me | Theorems.hex_95.hex_97.Thm_QStateSearch_QS4_sup_regular
-- name    : QStateSearch.QS4.sup_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:37.979121+00:00
-- url     : https://prove2.me/theorems/95978fe5-89a8-59da-afd5-b070b5f12151
-- title:
--   Regularity of $\psi\mapsto\max_P|\mathrm{Acc}_{R_\psi}-\mathrm{Acc}_I|$ and of $\mathrm{val}_{R_\psi}$
-- statement:
--   Let $V$ be a classical-message verifier. Then
--
--   1. the map $\psi\mapsto\max_P\big|\mathrm{Acc}_{R_\psi}(V,P)-\mathrm{Acc}_I(V,P)\big|$ is continuous on $\mathbb C^D$;
--   2. the map $\psi\mapsto\mathrm{val}_{R_\psi}(V)=\max_P\mathrm{Acc}_{R_\psi}(V,P)$ is continuous;
--   3. for every unit vector $\psi$, $0\le\max_P\big|\mathrm{Acc}_{R_\psi}(V,P)-\mathrm{Acc}_I(V,P)\big|\le1$.
--
--   The maxima are over deterministic classical provers. Only finitely many prover response functions on the protocol's transcript tree matter, so each maximum is a maximum of finitely many continuous functions; this is the regularity used to integrate the bound of Theorem 4 over the Haar-random state.
--
--   **Formalization Note.** $\max_P$ is `⨆ P : Prover`; $R_\psi$ is `refl ψ`, defined for every vector, and unitary on the unit sphere.
-- source:
--   Barhoush, Quantum State Search with Classical Interactive Advice, arXiv:2610.25657 (STOC 2027 submission #1334), proof of Theorem 4, first paragraph, p.13 ("there are finitely many possible deterministic response functions ... acceptance probabilities for each fixed prover are continuous in psi").

import Mathlib
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_f1.hex_4f.Def_QStateSearch_AccW
import Definitions.hex_74.hex_b7.Def_QStateSearch_val
import Definitions.hex_93.hex_d1.Def_QStateSearch_refl
open Matrix

namespace QStateSearch.QS4

theorem sup_regular {D : ℕ} {W : Type} [Fintype W] [DecidableEq W] (V : Verifier D W) :
    Continuous (fun ψ : EuclideanSpace ℂ (Fin D) => ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P|) ∧
    Continuous (fun ψ : EuclideanSpace ℂ (Fin D) => val V (refl ψ)) ∧
    (∀ ψ : EuclideanSpace ℂ (Fin D), ‖ψ‖ = 1 →
      0 ≤ ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| ∧
      ⨆ P : Prover, |AccW V (refl ψ) P - AccW V 1 P| ≤ 1) := by sorry

end QStateSearch.QS4
