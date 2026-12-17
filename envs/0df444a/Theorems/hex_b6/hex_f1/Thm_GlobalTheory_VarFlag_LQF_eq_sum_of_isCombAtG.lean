-- Prove2me | Theorems.hex_b6.hex_f1.Thm_GlobalTheory_VarFlag_LQF_eq_sum_of_isCombAtG
-- name    : GlobalTheory.VarFlag.LQF.eq_sum_of_isCombAtG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:37:02.588612+00:00
-- url     : https://prove2.me/theorems/b6f10600-7db3-5ad6-9184-84e04e3bc73b
-- title:
--   LQF: eq sum of is Comb At G
-- statement:
--   The LQF construction uses the eq sum of is Comb At G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagModelToFlagBundleLocallyQuasiFinite.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagModelToFlagBundleLocallyQuasiFinite.lean#L73-L77

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesExist
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_1a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelToFlagBundleLocallyQuasiFinite
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_FlagMod_initSpan_le_of_tri
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VarFlag GlobalTheory.VarFlag.LQF
open GlobalTheory.FlagMod (FlagCover FlagModel Frames initSpan initSpan_le_of_tri)
open GlobalTheory.ShFam (EigFrame FlagCpt)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.VarFlag.LQF.eq_sum_of_isCombAtG {Y : Model Xo c (RingHom.id c.F)} {K : Type} [Field K] {x x' : Sp K ⟶ Y.X} (e : x' = x)
    {m : ℕ} (u : Fin m → TanM x Y.t.G) (cf : Fin m → K) (w : TanM x Y.t.G)
    (h : IsCombAtG Y.t x' (fun j => (tv (u j)).left) cf (tv w).left) : w = ∑ j, cf j • u j := by sorry
