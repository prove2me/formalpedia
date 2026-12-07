-- Prove2me | Theorems.hex_49.hex_3d.Thm_GlobalTheory_finite_support_sum_log_max_one_adicAbv
-- name    : GlobalTheory.finite_support_sum_log_max_one_adicAbv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:39:27.330723+00:00
-- url     : https://prove2.me/theorems/493dd646-4a28-55e1-8d64-df09ae54a4db
-- title:
--   Global Theory: finite support sum log max one adic Abv
-- statement:
--   The Global Theory construction uses the finite support sum log max one adic Abv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSupportSumLogMaxOneAdicAbv.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSupportSumLogMaxOneAdicAbv.lean#L27-L38

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_9f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportSumLogMaxOneAdicAbv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory

theorem GlobalTheory.finite_support_sum_log_max_one_adicAbv :
    ∀ (F : Type) [Field F] [NumberField F] (s : Finset F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ∑ c ∈ s, Real.log (max 1 (NumberField.HeightOneSpectrum.adicAbv F v c))).Finite := by sorry
