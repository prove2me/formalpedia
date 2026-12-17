-- Prove2me | Theorems.hex_d3.hex_66.Thm_GlobalTheory_InertSuppChar_char_eq_one
-- name    : GlobalTheory.InertSuppChar.char_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:08.575636+00:00
-- url     : https://prove2.me/theorems/d366a87f-9bed-5e59-b7df-dbfa61847749
-- title:
--   Inert Supp Char: char eq one
-- statement:
--   The Inert Supp Char construction uses the char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterEqOneSplitInert.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterEqOneSplitInert.lean#L44-L66

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryCharacterTrivialAtNonsplitPlace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_27.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotent
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingSphericalOffModulus
import Definitions.hex_2a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCharEqOneOfForallCircleCharStatement
import Definitions.hex_bd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppInertUnitaryAdelicPointComponentAtPrimesStatement
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertSupportedUnitaryPointIntegralCofiniteStatement
import Definitions.hex_71.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPrimeComponentFinsetProdStatement
import Definitions.hex_96.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonSplitSupportedFinitePartIntegralInertStatement
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProdLocalComponentsEqPrimePartStatement
import Definitions.hex_62.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterEqOneSplitInert
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_58.hex_ad.Thm_GlobalTheory_AdelicUnimod_char_eq_one
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_8b.hex_f0.Thm_GlobalTheory_UnitaryCharacter_char_eq_one
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.InertSuppChar

theorem GlobalTheory.InertSuppChar.char_eq_one : ∀ {D : Formalism.BasicNotions.D7} (V : Formalism.BasicNotions.TH.HSp D), V.gram = 1 → ∀ (ν : Formalism.MainNotions.StandardLatticesGL3.GA D V.rank →* ℂˣ),
  (∀ k : Formalism.MainNotions.StandardLatticesGL3.GA D V.rank, Formalism.MainNotions.StandardLatticesGL3.SuppSplit D (k : GL (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) → ν k = 1) →
  (∀ k : Formalism.MainNotions.StandardLatticesGL3.GA D V.rank, Formalism.MainNotions.StandardLatticesGL3.SuppInert D (k : GL (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) →
    Formalism.MainNotions.StandardLatticesGL3.IntG D (k : GL (Fin V.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) → ν k = 1) →
  ∀ x, ν x = 1 := by sorry
