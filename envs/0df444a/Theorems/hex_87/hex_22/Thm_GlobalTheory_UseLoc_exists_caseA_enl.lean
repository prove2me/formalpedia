-- Prove2me | Theorems.hex_87.hex_22.Thm_GlobalTheory_UseLoc_exists_caseA_enl
-- name    : GlobalTheory.UseLoc.exists_caseA_enl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:40.901313+00:00
-- url     : https://prove2.me/theorems/87228693-c6ab-5349-91a3-bcefc2742e9b
-- title:
--   Use Loc: exists case A enl
-- statement:
--   The Use Loc construction uses the exists case A enl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalKsOne.lean#L33-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalKsOne.lean#L33-L52

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostCompletionLeMaxUnramifiedPadic
import Definitions.hex_6a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOne
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
open GlobalTheory GlobalTheory.UseLoc

theorem GlobalTheory.UseLoc.exists_caseA_enl : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E (D.nd.l i)), D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q →
    D.nd.l i ≠ D.host.d → ∃ C : TruncatedSeriesCountingIdentities.CoefExt D i w hw, CaseA (D.nbr i w hw).Kw C.LL := by sorry
