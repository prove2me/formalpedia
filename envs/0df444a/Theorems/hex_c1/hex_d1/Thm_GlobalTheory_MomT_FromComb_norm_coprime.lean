-- Prove2me | Theorems.hex_c1.hex_d1.Thm_GlobalTheory_MomT_FromComb_norm_coprime
-- name    : GlobalTheory.MomT.FromComb.norm_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:34:56.706583+00:00
-- url     : https://prove2.me/theorems/c1d10801-4faa-5d11-9833-85b9603de7e5
-- title:
--   From Comb: norm coprime
-- statement:
--   The From Comb construction uses the norm coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslateMomentsAllOfJetMomR.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TranslateMomentsAllOfJetMomR.lean#L34-L37

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem GlobalTheory.MomT.FromComb.norm_coprime {s : ℕ} (h : Nat.Coprime s p) : ‖(s : ℂ_[p])‖ = 1 := by sorry
