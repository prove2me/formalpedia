-- Prove2me | Theorems.hex_66.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_exists_change_inv
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.exists_change_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:56.334844+00:00
-- url     : https://prove2.me/theorems/66293b5d-df9c-5bb5-94d3-5210456ed7d1
-- title:
--   Col Val S: exists change inv
-- statement:
--   The Col Val S construction uses the exists change inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L63-L80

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
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) (w : Pl.Pl) {n : ℕ}
  (Q : HLat LL) (e : Q.ι ≃ Fin n)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.exists_change_inv (γ γ' : Matrix (Fin n) (Fin n) LL) (h : LocBasisG Pl w Q e γ)
    (h' : LocBasisG Pl w Q e γ') :
    ∃ k : Matrix (Fin n) (Fin n) (intW Pl w), IsUnit k.det ∧ γ'⁻¹ = k.map (intW Pl w).subtype * γ⁻¹ := by sorry
