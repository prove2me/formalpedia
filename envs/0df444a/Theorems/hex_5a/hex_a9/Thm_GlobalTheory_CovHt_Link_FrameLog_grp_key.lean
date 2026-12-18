-- Prove2me | Theorems.hex_5a.hex_a9.Thm_GlobalTheory_CovHt_Link_FrameLog_grp_key
-- name    : GlobalTheory.CovHt.Link.FrameLog.grp_key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:44:43.290376+00:00
-- url     : https://prove2.me/theorems/5aa97aea-f442-5f86-b7d9-77d0179bab74
-- title:
--   Frame Log: grp key
-- statement:
--   The Frame Log construction uses the grp key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSymEqSingle.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSymEqSingle.lean#L17-L28

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_66.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedAdd
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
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
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog

theorem GlobalTheory.CovHt.Link.FrameLog.grp_key {G : Type} [CommGroup G] {ι : Type} (s : Finset ι) (g0 : G) (E T : ι → G) (m0 q0 : ℤ) (m q t : ι → ℤ)
    (a c : ℕ) (h0 : m0 * a + q0 * c = 0) (h : ∀ i ∈ s, m i * a + q i * c = t i) :
    (g0 ^ m0 * ∏ i ∈ s, E i ^ m i) ^ a * (g0 ^ q0 * ∏ i ∈ s, E i ^ q i) ^ c * ∏ i ∈ s, (T i * (E i)⁻¹) ^ t i =
      ∏ i ∈ s, T i ^ t i := by sorry
