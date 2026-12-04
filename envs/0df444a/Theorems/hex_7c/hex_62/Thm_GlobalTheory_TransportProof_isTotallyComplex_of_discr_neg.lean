-- Prove2me | Theorems.hex_7c.hex_62.Thm_GlobalTheory_TransportProof_isTotallyComplex_of_discr_neg
-- name    : GlobalTheory.TransportProof.isTotallyComplex_of_discr_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:42.280475+00:00
-- url     : https://prove2.me/theorems/7c62baba-a5b8-505d-9419-f3d3a0ea6ba4
-- title:
--   Transport Proof: is Totally Complex of discr neg
-- statement:
--   The Transport Proof construction uses the is Totally Complex of discr neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertClassFieldLatticeTransport.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertClassFieldLatticeTransport.lean#L42-L52

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_c2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmCurveTorsionTransportSecondPeriod
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFieldExistsSqrtNegDiscrStatement
import Definitions.hex_14.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModuleStatement
import Definitions.hex_f8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRatStatement
import Definitions.hex_f9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtensionStatement
import Definitions.hex_87.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCMTypeOfEmbeddingsCardEqFinrankStatement
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisConjHeckeCharacterFinitePartEqOneStatement
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumCoordinateIsAlgebraicStatement
import Definitions.hex_fc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjToricPeriodCoordinateSumOverClassesStatement
import Definitions.hex_42.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquidistributedIdealClassesOfHilbertClassFieldJStatement
import Definitions.hex_51.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertClassFieldLatticeTransport
import Theorems.hex_73.hex_d6.Thm_GlobalTheory_ToricTransport_coordIn_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn coordIn_div)
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.TransportProof

theorem GlobalTheory.TransportProof.isTotallyComplex_of_discr_neg {K : Type} [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2)
    (h : discr K < 0) : IsTotallyComplex K := by sorry
