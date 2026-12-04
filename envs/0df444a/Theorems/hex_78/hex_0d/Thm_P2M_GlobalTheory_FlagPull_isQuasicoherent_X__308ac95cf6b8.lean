-- Prove2me | Theorems.hex_78.hex_0d.Thm_P2M_GlobalTheory_FlagPull_isQuasicoherent_X__308ac95cf6b8
-- name    : P2M_GlobalTheory_FlagPull_isQuasicoherent_X__308ac95cf6b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:56:42.038095+00:00
-- url     : https://prove2.me/theorems/780d33b5-19b0-5afa-adf3-023dc91ff312
-- title:
--   P2 M Global Theory Flag Pull is Quasicoherent X  308ac95cf6b8: P2 M Global Theory Flag Pull is Quasicoherent X  308ac95cf6b8
-- statement:
--   The P2 M Global Theory Flag Pull is Quasicoherent X  308ac95cf6b8 construction uses the P2 M Global Theory Flag Pull is Quasicoherent X  308ac95cf6b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesLineBundleFlag.lean#L41-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesLineBundleFlag.lean#L41-L79

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.FlagPull

theorem P2M_GlobalTheory_FlagPull_isQuasicoherent_X__308ac95cf6b8 {X : Scheme.{0}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {s : ℕ} (h₃ : IsVB S.X₃ s) [S.X₁.IsQuasicoherent] : S.X₂.IsQuasicoherent := by sorry

alias «GlobalTheory».«FlagPull».«isQuasicoherent_X₂» := P2M_GlobalTheory_FlagPull_isQuasicoherent_X__308ac95cf6b8
