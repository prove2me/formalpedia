-- Prove2me | Theorems.hex_b3.hex_71.Thm_GlobalTheory_FlagQ_Lifts_flagPt_eq_iff_par
-- name    : GlobalTheory.FlagQ.Lifts.flagPt_eq_iff_par
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:40:36.54573+00:00
-- url     : https://prove2.me/theorems/b371ab23-47b4-5a16-8d91-8dcc49a785a5
-- title:
--   Lifts: flag Pt eq iff par
-- statement:
--   The Lifts construction uses the flag Pt eq iff par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean#L20-L37

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FlagQ GlobalTheory.FlagQ.Lifts
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.FlagQ.Lifts.flagPt_eq_iff_par {K : Type} [Field K] (G H : ι → GL (Fin N) K) (B C : Mat (fun _ : ι => N) K)
    (hG : ∀ τ, (G τ).1 = (B τ).transpose) (hH : ∀ τ, (H τ).1 = (C τ).transpose) :
    flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd G = flagPt Prod.fst Prod.snd H ↔
      Par (fun _ => N) ⊤ (C * B⁻¹) := by sorry
