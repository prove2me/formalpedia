-- Prove2me | Theorems.hex_cd.hex_0c.Thm_PositivityTheory_EqVol_eqVolSD_of
-- name    : PositivityTheory.EqVol.eqVolSD_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:30.929446+00:00
-- url     : https://prove2.me/theorems/cd0c1384-c94a-5d1b-9ee6-107c43bca78e
-- title:
--   Eq Vol: eq Vol SD of
-- statement:
--   The Eq Vol construction uses the eq Vol SD of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/EqVolSDOf.lean#L54-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/EqVolSDOf.lean#L54-L73

import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_1c.hex_82.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_SameUpToScalars
import Definitions.hex_1b.hex_4e.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_EqVolSDOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
  ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates

theorem PositivityTheory.EqVol.eqVolSD_of (hL : GlobalTheory.Published.Landherr) (hH : GlobalTheory.Published.HasseNormSt) (h0 : EqVolFD) (h1 : Isotropic)
    (h2 : DualTransport) (h3 : LocalToAdelic) : EqVolSD := by sorry
