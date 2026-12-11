-- Prove2me | Theorems.hex_97.hex_07.Thm_GlobalTheory_HodgeQuotRank_span_image_span
-- name    : GlobalTheory.HodgeQuotRank.span_image_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:40:02.271834+00:00
-- url     : https://prove2.me/theorems/9707853e-e9f0-5936-8765-24dcc39eb9a5
-- title:
--   Hodge Quot Rank: span image span
-- statement:
--   The Hodge Quot Rank construction uses the span image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationSubDeRham.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationSubDeRham.lean#L22-L32

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
import Definitions.hex_39.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplementStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationSubDeRham
import Theorems.hex_d7.hex_fc.Thm_GlobalTheory_DeRhamSheaf_VB_bcBasis_apply
import Theorems.hex_ac.hex_c7.Thm_GlobalTheory_DeRhamSheaf_VB_exists_transition
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_DeRhamSheaf_VB_isAbelianScheme_onAff
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_DeRhamSheaf_VB_smooth_onAff
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_UU_TowerEx_exists_transition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeQuotRank
open GlobalTheory.Published.AbelianDeRham (bcMor)
open GlobalTheory.DeRhamSheaf.VB (exists_transition isAbelianScheme_onAff smooth_onAff bcBasis bcBasis_apply)
open GlobalTheory.Twist (resM resM_resM resM_smul)

theorem GlobalTheory.HodgeQuotRank.span_image_span {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (f : M →ₛₗ[σ] M') (s : Set M) :
    Submodule.span R' (f '' Submodule.span R s) = Submodule.span R' (f '' s) := by sorry
