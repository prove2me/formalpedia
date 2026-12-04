-- Prove2me | Theorems.hex_a0.hex_99.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_mem_iff_of_locBasis
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.mem_iff_of_locBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:30.528454+00:00
-- url     : https://prove2.me/theorems/a0999c51-577f-50d2-94aa-203b36aea1c4
-- title:
--   Col Val S: mem iff of loc Basis
-- statement:
--   The Col Val S construction uses the mem iff of loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L98-L103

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

theorem Formalism.L2.GlobalTheoryTheory.ColValS.mem_iff_of_locBasis (D : D7) (w : D.what₂.places.Pl) {n : ℕ} (lam : D.what₂.Tau → DomWeight n)
    (Q : D.what₂.Tau → HLat D.what₂.LL) (e : ∀ τ, (Q τ).ι ≃ Fin n) (γ γ' : D.what₂.Tau → Matrix (Fin n) (Fin n) D.what₂.LL)
    (h : ∀ τ, LocBasis D w (Q τ) (e τ) (γ τ)) (h' : ∀ τ, LocBasis D w (Q τ) (e τ) (γ' τ))
    (p : MvPolynomial (D.what₂.Tau × Fin n × Fin n) D.what₂.LL) :
    actAll lam (fun τ => (γ τ)⁻¹) p ∈ IntSpanAt D w lam ↔ actAll lam (fun τ => (γ' τ)⁻¹) p ∈ IntSpanAt D w lam := by sorry
