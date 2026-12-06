-- Prove2me | Theorems.hex_be.hex_9a.Thm_GlobalTheory_CentralOps_Rg_polyFun_add
-- name    : GlobalTheory.CentralOps.Rg.polyFun_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:54:35.155663+00:00
-- url     : https://prove2.me/theorems/be9ac724-f557-5952-a786-3c6afbb6172b
-- title:
--   Rg: poly Fun add
-- statement:
--   The Rg construction uses the poly Fun add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/EnvRepAllInjective.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/EnvRepAllInjective.lean#L44-L45

import Mathlib
import Definitions.hex_cb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAutOfMemAutForms
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamilyStatement
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyFunMemSmoothVectors
import Definitions.hex_a7.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightLieDerivativeRealEntryPolynomialFunctionStatement
import Definitions.hex_a7.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_EnvRepAllInjective
import Theorems.hex_9b.hex_90.Thm_GlobalTheory_CentralOps_polyFun_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentralOps GlobalTheory.CentralOps.Rg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem GlobalTheory.CentralOps.Rg.polyFun_add (P Q : PolyE V) : polyFun θ V (P + Q) = polyFun θ V P + polyFun θ V Q := by sorry
