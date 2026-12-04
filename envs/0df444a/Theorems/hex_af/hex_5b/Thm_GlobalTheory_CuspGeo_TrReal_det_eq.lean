-- Prove2me | Theorems.hex_af.hex_5b.Thm_GlobalTheory_CuspGeo_TrReal_det_eq
-- name    : GlobalTheory.CuspGeo.TrReal.det_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:30:54.465475+00:00
-- url     : https://prove2.me/theorems/af5b002b-638f-5302-8376-27f22ff3a7ab
-- title:
--   Tr Real: det eq
-- statement:
--   The Tr Real construction uses the det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TraceFormRealCoordinatesIntegralGram.lean#L192-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TraceFormRealCoordinatesIntegralGram.lean#L192-L204

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ea.hex_32.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogNormEstimates
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceFormRealCoordinatesIntegralGram
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.TrReal
variable (I : AutInst)

theorem GlobalTheory.CuspGeo.TrReal.det_eq {N : ℕ} {e e' : Fin N → Fin I.n → I.E} (he : IsZBasis I e) (he' : IsZBasis I e') (c : ℕ) (hc1 : 1 ≤ c)
    (B B' : Matrix (Fin N) (Fin N) ℤ) (hB : ∀ i j, (B i j : ℚ) = c * trForm I (e i) (e j))
    (hB' : ∀ i j, (B' i j : ℚ) = c * trForm I (e' i) (e' j)) : B'.det = B.det := by sorry
