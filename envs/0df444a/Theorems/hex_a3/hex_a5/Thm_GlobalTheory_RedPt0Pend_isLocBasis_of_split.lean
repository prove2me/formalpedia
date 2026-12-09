-- Prove2me | Theorems.hex_a3.hex_a5.Thm_GlobalTheory_RedPt0Pend_isLocBasis_of_split
-- name    : GlobalTheory.RedPt0Pend.isLocBasis_of_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:45:08.816027+00:00
-- url     : https://prove2.me/theorems/a3a597c2-7d55-5cf7-b8c1-2b99b999d3da
-- title:
--   Red Pt0 Pend: is Loc Basis of split
-- statement:
--   The Red Pt0 Pend construction uses the is Loc Basis of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralPendingObjectSymmetricFormsLevel.lean#L24-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIntegralPendingObjectSymmetricFormsLevel.lean#L24-L65

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_e5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FnOfMapInjective
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ClassLatticeSelfDual
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsLocBasisClsP
import Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoMTSOfGaInv
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PtCoMemIntSpan
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPtEmbOfCoordInt
import Definitions.hex_4b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPendingObjectSymmetricFormsLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.RedPt0Pend
open Matrix

theorem GlobalTheory.RedPt0Pend.isLocBasis_of_split {E : Type} [Field E] [NumberField E] {N n : ℕ} (hN : n + 1 = N) {p : ℕ} (hp : p.Prime)
    (L : Set (Fin N → E)) (L' : Submodule (𝓞 E) (Fin n → E)) (B : GL (Fin n) E) (hB : IsLocBasis p (L' : Set (Fin n → E)) B)
    (B' : GL (Fin N) E)
    (h : ∀ v : Fin N → E, (B' : Matrix (Fin N) (Fin N) E) *ᵥ v ∈ L ↔
      (B : Matrix (Fin n) (Fin n) E) *ᵥ (fun i : Fin n => v ⟨i, by omega⟩) ∈ L' ∧
        v ⟨n, by omega⟩ ∈ (algebraMap (𝓞 E) E).range) : IsLocBasis p L B' := by sorry
