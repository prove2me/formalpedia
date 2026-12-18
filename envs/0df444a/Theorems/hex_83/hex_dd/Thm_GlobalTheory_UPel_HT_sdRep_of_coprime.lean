-- Prove2me | Theorems.hex_83.hex_dd.Thm_GlobalTheory_UPel_HT_sdRep_of_coprime
-- name    : GlobalTheory.UPel.HT.sdRep_of_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:48:46.430253+00:00
-- url     : https://prove2.me/theorems/83dd7d7b-05ea-5dac-bb5a-e1afc658a6be
-- title:
--   HT: sd Rep of coprime
-- statement:
--   The HT construction uses the sd Rep of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelKernelBoundedRepresentableOfCoprime.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelKernelBoundedRepresentableOfCoprime.lean#L14-L35

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_8b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinTrickFamilySiegelKernelKilledStatement
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepPrincipalSiegelAdjointOrderActionStatement
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyIdempotentImageOpenLocusStatement
import Definitions.hex_b4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelKernelBoundedRepresentableOfCoprime
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor GlobalTheory.EndLoc

theorem GlobalTheory.UPel.HT.sdRep_of_coprime : ∀ (h M d : ℕ), 1 ≤ h → 3 ≤ M → Odd M → 0 < d → M.Coprime d → SDRep h M d := by sorry
