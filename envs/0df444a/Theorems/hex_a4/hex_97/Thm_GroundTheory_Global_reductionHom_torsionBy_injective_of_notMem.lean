-- Prove2me | Theorems.hex_a4.hex_97.Thm_GroundTheory_Global_reductionHom_torsionBy_injective_of_notMem
-- name    : GroundTheory.Global.reductionHom_torsionBy_injective_of_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:37.388459+00:00
-- url     : https://prove2.me/theorems/a4972ead-fc0a-52e1-96d5-3f2fb364ea01
-- title:
--   Global: reduction Hom torsion By injective of not Mem
-- statement:
--   The Global construction uses the reduction Hom torsion By injective of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L198-L201

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
open NumberField IsDedekindDomain
variable {F : Type*} [Field F] [NumberField F] (𝔮 : HeightOneSpectrum (𝓞 F))
  (W : WeierstrassCurve (𝔮.valuationSubringAtPrime F)) [W.IsElliptic] [DecidableEq F]
  [DecidableEq (ResidueField (𝔮.valuationSubringAtPrime F))]

theorem GroundTheory.Global.reductionHom_torsionBy_injective_of_notMem {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔮.asIdeal) :
    Function.Injective
      ((reductionHom F W).comp (AddSubgroup.torsionBy (curveK F W).Point n).subtype) := by sorry
