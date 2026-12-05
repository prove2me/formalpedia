-- Prove2me | Theorems.hex_8a.hex_9c.Thm_PositivityTheory_Sph_finInert_of
-- name    : PositivityTheory.Sph.finInert_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:17:24.462481+00:00
-- url     : https://prove2.me/theorems/8a9c4949-8a0a-535c-9169-7ed3b967b77c
-- title:
--   Sph: fin Inert of
-- statement:
--   The Sph construction uses the fin Inert of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FinInert.lean#L219-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FinInert.lean#L219-L229

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_29.hex_7d.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FinInert
import Theorems.hex_95.hex_2b.Thm_PositivityTheory_ThK_finInert_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {v : Pl F}

theorem PositivityTheory.Sph.finInert_of (hV : VacInert) (hF : SphFun) (hA : LocRepEx) : FinInert := by sorry
