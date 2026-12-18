-- Prove2me | Theorems.hex_ac.hex_a2.Thm_GlobalTheory_CovHt_Link_FrameLog_rootSym_eq_single
-- name    : GlobalTheory.CovHt.Link.FrameLog.rootSym_eq_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:44:38.408687+00:00
-- url     : https://prove2.me/theorems/aca2744c-c3f2-5a9c-92e3-bed87438d95d
-- title:
--   Frame Log: root Sym eq single
-- statement:
--   The Frame Log construction uses the root Sym eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSymEqSingle.lean#L177-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSymEqSingle.lean#L177-L185

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_66.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedAdd
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
variable {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j)

theorem GlobalTheory.CovHt.Link.FrameLog.rootSym_eq_single (a : ℕ → Bool) (R : Option ℝ) (x : DV.Rt D.what₂.Tau N) :
    rootSym S.Dw a R (DV.tauEmb D x.1) x.2 = Finsupp.single (a, R, .inl ((RootSum.rootLetter S x).1,
      ((RootSum.rootLetter S x).2 : ℕ))) (if (x.2 : ℕ) < S.Dw.p then 1 else -1) := by sorry
