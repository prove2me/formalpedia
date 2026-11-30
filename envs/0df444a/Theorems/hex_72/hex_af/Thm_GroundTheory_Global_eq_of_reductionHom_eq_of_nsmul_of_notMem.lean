-- Prove2me | Theorems.hex_72.hex_af.Thm_GroundTheory_Global_eq_of_reductionHom_eq_of_nsmul_of_notMem
-- name    : GroundTheory.Global.eq_of_reductionHom_eq_of_nsmul_of_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:34.788371+00:00
-- url     : https://prove2.me/theorems/72af97a5-dc37-5f2d-829a-844de3760e80
-- title:
--   Global: eq of reduction Hom eq of nsmul of not Mem
-- statement:
--   The Global construction uses the eq of reduction Hom eq of nsmul of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L203-L206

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

theorem GroundTheory.Global.eq_of_reductionHom_eq_of_nsmul_of_notMem {n : ℕ} (hn : (n : 𝓞 F) ∉ 𝔮.asIdeal)
    {P Q : (curveK F W).Point} (hP : n • P = 0) (hQ : n • Q = 0)
    (h : reductionHom F W P = reductionHom F W Q) : P = Q := by sorry
