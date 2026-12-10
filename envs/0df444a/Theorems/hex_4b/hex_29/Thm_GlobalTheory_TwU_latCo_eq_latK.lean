-- Prove2me | Theorems.hex_4b.hex_29.Thm_GlobalTheory_TwU_latCo_eq_latK
-- name    : GlobalTheory.TwU.latCo_eq_latK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:58:22.493485+00:00
-- url     : https://prove2.me/theorems/4b2998ce-a1ec-566e-9a0c-e690b5139a0d
-- title:
--   Tw U: lat Co eq lat K
-- statement:
--   The Tw U construction uses the lat Co eq lat K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsMidLevIff.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsMidLevIff.lean#L71-L75

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemMoveLevUloc
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
variable {sp : Spaces R F E}

theorem GlobalTheory.TwU.latCo_eq_latK (J : Matrix (Fin N) (Fin N) E) (co : GL (Fin N) E) (h : toLE co = stdCo (sp.cm.sig : E →+* E) J) (a : 𝓞 E)
    (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Lb : Submodule (𝓞 E) (Fin N → E)) :
    latCo sp J co a y Lb = latK sp J a y Lb := by sorry
