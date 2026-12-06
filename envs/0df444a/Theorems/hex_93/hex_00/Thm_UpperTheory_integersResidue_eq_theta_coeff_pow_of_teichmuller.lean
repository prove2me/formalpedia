-- Prove2me | Theorems.hex_93.hex_00.Thm_UpperTheory_integersResidue_eq_theta_coeff_pow_of_teichmuller
-- name    : UpperTheory.integersResidue_eq_theta_coeff_pow_of_teichmuller
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:21:46.578003+00:00
-- url     : https://prove2.me/theorems/9300e108-9175-514b-8101-5e54d3376247
-- title:
--   Upper Theory: integers Residue eq theta coeff pow of teichmuller
-- statement:
--   The Upper Theory construction uses the integers Residue eq theta coeff pow of teichmuller property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/IntegersResidueEqThetaCoeffPowOfTeichmuller.lean#L37-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/IntegersResidueEqThetaCoeffPowOfTeichmuller.lean#L37-L67

import Definitions.hex_54.hex_98.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiAZero
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TorsionOfVec
import Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
import Definitions.hex_b1.hex_51.Def_Development_AutomorphicArithmetic_EtaleIdempotents_IntegersResidueEqThetaCoeffPowOfTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct GlobalTheory.LogCris DividedPowers UpperTheory.Ru.crystallineComparison

theorem UpperTheory.integersResidue_eq_theta_coeff_pow_of_teichmuller :
    ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (N : ℕ), Pb.Mid.TeichmullerCongruence r N → ∀ (x : OK l K) (w : Ainf l),
        theta0 l w = okToOC l K x → gRes r x = Ideal.Quotient.mk _ (w.coeff 0) ^ l ^ N := by sorry
