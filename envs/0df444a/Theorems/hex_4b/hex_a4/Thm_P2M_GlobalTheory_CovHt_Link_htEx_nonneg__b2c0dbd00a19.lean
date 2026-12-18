-- Prove2me | Theorems.hex_4b.hex_a4.Thm_P2M_GlobalTheory_CovHt_Link_htEx_nonneg__b2c0dbd00a19
-- name    : P2M_GlobalTheory_CovHt_Link_htEx_nonneg__b2c0dbd00a19
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:12.950852+00:00
-- url     : https://prove2.me/theorems/4ba4bb48-d2d3-5764-8fe4-b9ed93c23e59
-- title:
--   P2 M Global Theory Cov Ht Link ht Ex nonneg  b2c0dbd00a19: P2 M Global Theory Cov Ht Link ht Ex nonneg  b2c0dbd00a19
-- statement:
--   The P2 M Global Theory Cov Ht Link ht Ex nonneg  b2c0dbd00a19 construction uses the P2 M Global Theory Cov Ht Link ht Ex nonneg  b2c0dbd00a19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L28-L32

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem P2M_GlobalTheory_CovHt_Link_htEx_nonneg__b2c0dbd00a19 (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p.Prime) : 0 ≤ htEx E p := by sorry

alias «GlobalTheory».«CovHt».«Link».«htEx_nonneg'» := P2M_GlobalTheory_CovHt_Link_htEx_nonneg__b2c0dbd00a19
