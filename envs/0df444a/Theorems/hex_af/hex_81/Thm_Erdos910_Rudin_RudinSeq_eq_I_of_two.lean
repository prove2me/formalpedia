-- Prove2me | Theorems.hex_af.hex_81.Thm_Erdos910_Rudin_RudinSeq_eq_I_of_two
-- name    : Erdos910.Rudin.RudinSeq.eq_I_of_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:33.611619+00:00
-- url     : https://prove2.me/theorems/af8198cd-9ba7-5e7d-bb69-397f62f24190
-- title:
--   A subcontinuum through two special points is everything
-- statement:
--   $Q$ is a sequence of chains $\Gamma_0, \Gamma_1, \dots$ with Rudin's properties 1.2 (1)–(5) (`RudinSeq`): each $\Gamma_{n+1}^*$ lies in the interior of $\Gamma_n^*$, its links refine those of $\Gamma_n$, and the chains have the cyclic types $(a,b,c), (b,c,a), (c,a,b), \dots$. Its continuum is $I = \bigcap_n \Gamma_n^*$. If $C \subseteq I$ is closed and preconnected and contains two of $a, b, c$, then
--   $$C = I.$$
--
--   _Role:_ the key step in proving that $I$ is indecomposable.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean#L242-L253

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.RudinSeq
variable (Q : RudinSeq E)

theorem Erdos910.Rudin.RudinSeq.eq_I_of_two {C : Set E} (hC : IsClosed C) (hpc : IsPreconnected C) (hCI : C ⊆ Q.I)
    (h : (Q.a ∈ C ∧ Q.b ∈ C) ∨ (Q.b ∈ C ∧ Q.c ∈ C) ∨ (Q.a ∈ C ∧ Q.c ∈ C)) : C = Q.I := by sorry
