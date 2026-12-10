-- Prove2me | Theorems.hex_cc.hex_86.Thm_P2M_GlobalTheory_TwV_Xc_Emat_unit_mat__19d442a01208
-- name    : P2M_GlobalTheory_TwV_Xc_Emat_unit_mat__19d442a01208
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:44:24.855475+00:00
-- url     : https://prove2.me/theorems/cc8603d7-b0d9-5ed4-853c-6d65dd57330d
-- title:
--   P2 M Global Theory Tw V Xc Emat unit mat  19d442a01208: P2 M Global Theory Tw V Xc Emat unit mat  19d442a01208
-- statement:
--   The P2 M Global Theory Tw V Xc Emat unit mat  19d442a01208 construction uses the P2 M Global Theory Tw V Xc Emat unit mat  19d442a01208 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ToMatrixCoMulSymm.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ToMatrixCoMulSymm.lean#L42-L52

import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.Emat
open Matrix

theorem P2M_GlobalTheory_TwV_Xc_Emat_unit_mat__19d442a01208 {n N : ℕ} (hk : n = N) {E' : Type} [Field E'] [StarRing E'] (co coi γ J : Matrix (Fin N) (Fin N) E')
    (h1 : star co * co = J) (h2 : star γ * J * γ = J) (h3 : co * coi = 1) :
    (co * γ * coi).submatrix (finCongr hk) (finCongr hk) * star ((co * γ * coi).submatrix (finCongr hk) (finCongr hk)) = 1 := by sorry

alias «GlobalTheory».«TwV».«Xc».«Emat».«unit_mat'» := P2M_GlobalTheory_TwV_Xc_Emat_unit_mat__19d442a01208
