-- Prove2me | Theorems.hex_56.hex_52.Thm_GlobalTheory_AV_AbVar_InvDegInverse_finite_invKer
-- name    : GlobalTheory.AV.AbVar.InvDegInverse.finite_invKer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:24.902001+00:00
-- url     : https://prove2.me/theorems/5652ed5b-4fbb-5376-9507-9299c977e5eb
-- title:
--   Inv Deg Inverse: finite inv Ker
-- statement:
--   The Inv Deg Inverse construction uses the finite inv Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiInverseDeg.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiInverseDeg.lean#L36-L39

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyCompIffAndDegreeMul
import Definitions.hex_77.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoIffDegEqOne
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
import Definitions.hex_44.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKer
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CancelOfSurjectiveAbelianVarietyHom
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_94.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientOfGaloisStableFiniteSubgroupStatement
import Definitions.hex_ec.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLPowerTorsionKernelEqLPartIsogenyDegreeStatement
import Definitions.hex_31.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseDeg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.AbVar.InvDegInverse
variable {K : Type} [Field K]

theorem GlobalTheory.AV.AbVar.InvDegInverse.finite_invKer {A B : AbVar K} (f : A ⟶ B) (hf : IsIsogeny f) : Finite (invKer f) := by sorry
