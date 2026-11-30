-- Prove2me | Theorems.hex_b3.hex_6f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_domW_wtA
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.domW_wtA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:11:10.843233+00:00
-- url     : https://prove2.me/theorems/b36fc8ea-edac-5e90-8e50-b60bb5297e7e
-- title:
--   H1alg Link: dom W wt A
-- statement:
--   The H1alg Link construction uses the dom W wt A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/SpanResCharNeBot.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/SpanResCharNeBot.lean#L66-L76

import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_b6.hex_76.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorSt
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
open Formalism.L2.Pj.Crude
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
variable {D : D7}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.domW_wtA {j : ℕ} {Hh : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum Hh)
    (w : WeightFamilies.Wt D j) : DomW Dw (wtA w) := by sorry
