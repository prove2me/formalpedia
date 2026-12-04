-- Prove2me | Theorems.hex_bb.hex_3c.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Arith_fill_eq_wPl__dc3b5028071e
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Arith_fill_eq_wPl__dc3b5028071e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:48.606142+00:00
-- url     : https://prove2.me/theorems/bb3c8f04-7330-5e9a-b9bc-325ef81e6a55
-- title:
--   P2 M Formalism L2 Global Theory Theory Arith fill eq w Pl  dc3b5028071e: P2 M Formalism L2 Global Theory Theory Arith fill eq w Pl  dc3b5028071e
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Arith fill eq w Pl  dc3b5028071e construction uses the P2 M Formalism L2 Global Theory Theory Arith fill eq w Pl  dc3b5028071e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ArithP.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ArithP.lean#L138-L140

import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Arith
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} {X : G.Inst D L} {C : Cst}

theorem P2M_Formalism_L2_GlobalTheoryTheory_Arith_fill_eq_wPl__dc3b5028071e {K : G.Consts} (w : D.what₂.places.Pl) (hF : G.ParametersFill X K w) :
    ∀ j ∈ SizeData₂.lifts D, ∀ z, G.fill X (G.bL L) j z = wPl D j z := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Arith».«fill_eq_wPl₂» := P2M_Formalism_L2_GlobalTheoryTheory_Arith_fill_eq_wPl__dc3b5028071e
