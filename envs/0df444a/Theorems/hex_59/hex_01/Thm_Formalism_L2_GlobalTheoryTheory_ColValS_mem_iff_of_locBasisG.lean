-- Prove2me | Theorems.hex_59.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_mem_iff_of_locBasisG
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.mem_iff_of_locBasisG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:42.196941+00:00
-- url     : https://prove2.me/theorems/59019a30-24b6-55ff-8f81-a608300f44be
-- title:
--   Col Val S: mem iff of loc Basis G
-- statement:
--   The Col Val S construction uses the mem iff of loc Basis G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L84-L96

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.ColValS.mem_iff_of_locBasisG {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) {Tau : Type}
    [Fintype Tau] (w : Pl.Pl) {n : ℕ} (lam : Tau → DomWeight n) (Q : Tau → HLat LL) (e : ∀ τ, (Q τ).ι ≃ Fin n)
    (γ γ' : Tau → Matrix (Fin n) (Fin n) LL) (h : ∀ τ, LocBasisG Pl w (Q τ) (e τ) (γ τ))
    (h' : ∀ τ, LocBasisG Pl w (Q τ) (e τ) (γ' τ)) (p : MvPolynomial (Tau × Fin n × Fin n) LL) :
    actAll lam (fun τ => (γ τ)⁻¹) p ∈ IntSpanAtG Pl w lam ↔ actAll lam (fun τ => (γ' τ)⁻¹) p ∈ IntSpanAtG Pl w lam := by sorry
