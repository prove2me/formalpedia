-- Prove2me | Theorems.hex_59.hex_15.Thm_UpperTheory_V_Lit_JL_dsAll
-- name    : UpperTheory.V.Lit.JL.dsAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:07.01688+00:00
-- url     : https://prove2.me/theorems/59157f29-f991-5a6a-8caa-1a375d29ee3b
-- title:
--   JL: ds All
-- statement:
--   The JL construction uses the ds All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/JacquetLanglandsLattices/GeneratedStableUnderW.lean#L325-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/JacquetLanglandsLattices/GeneratedStableUnderW.lean#L325-L368

import Definitions.hex_98.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LocF
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Definitions.hex_5a.hex_89.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CompositionMem
import Definitions.hex_3f.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_JacquetLanglandsLattices_GeneratedStableUnderW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.BasicNotions MeasureTheory GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.JL
open UpperTheory.V.Lit.JL.DiscreteSeriesWeights

theorem UpperTheory.V.Lit.JL.dsAll :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : DiscG F) (m : InfinitePlace F → ℕ) (c : InfinitePlace F → ℂ), (∀ v, IsDS π.V v (m v) (c v)) → ∃ φ ∈ π.V, φ ≠ 0 ∧ (∀ v, TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = (Complex.I * (m v + 2)) • φ ∧ TR.Eop v 0 0 φ - TR.Eop v 1 1 φ = Complex.I • (TR.Eop v 0 1 φ + TR.Eop v 1 0 φ)) := by sorry
