-- Prove2me | Theorems.hex_50.hex_bb.Thm_GlobalTheory_WachPlace_GalMats_Chain_res
-- name    : GlobalTheory.WachPlace.GalMats.Chain.res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:06:45.501685+00:00
-- url     : https://prove2.me/theorems/50bb42cf-212d-5bcc-95cd-947e2c130472
-- title:
--   Chain: res
-- statement:
--   The Chain construction uses the res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOfMulEqOne.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOfMulEqOne.lean#L114-L122

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace

theorem GlobalTheory.WachPlace.GalMats.Chain.res {Γ Γ' O F : Type} [Group Γ] [Group Γ'] [CommRing O] [Field F] {n t R : ℕ}
    {x : GalMats Γ O n t R} {red : O →+* F} {r : Γ →* GL (Fin n) O} {ψ : Fin t → Γ →* GL (Fin 1) O}
    {rs : Fin t → Fin R} {dim : Fin (R + 1) → ℕ} (h : x.Chain red r ψ rs dim) (ι : Γ' →* Γ) :
    (x.res ι).Chain red (r.comp ι) (fun s => (ψ s).comp ι) rs dim := by sorry
