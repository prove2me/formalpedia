-- Prove2me | Theorems.hex_71.hex_ac.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_HS_DeltaIndex_delta_eq_relIndex
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.DeltaIndex.delta_eq_relIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:03:33.363289+00:00
-- url     : https://prove2.me/theorems/71ac8e39-276f-5f84-adfa-71ed892049ec
-- title:
--   Delta Index: delta eq rel Index
-- statement:
--   The Delta Index construction uses the delta eq rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaEqLatticeIndex.lean#L48-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaEqLatticeIndex.lean#L48-L94

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_06.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaEqLatticeIndex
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.DeltaIndex
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS.DeltaIndex.delta_eq_relIndex (c : Matrix (Fin m) (Fin m) K) :
    delta c = (intVec K m).toAddSubgroup.relIndex (lam c).toAddSubgroup := by sorry
