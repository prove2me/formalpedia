-- Prove2me | Theorems.hex_56.hex_2f.Thm_GlobalTheory_LatChain_CrossOfRel_j_below_mem
-- name    : GlobalTheory.LatChain.CrossOfRel.j_below_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:14.07996+00:00
-- url     : https://prove2.me/theorems/562f9799-e78c-59a2-894e-9c328ae6dee2
-- title:
--   Cross Of Rel: j below mem
-- statement:
--   The Cross Of Rel construction uses the j below mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverIntegralMatrixConjugation.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverIntegralMatrixConjugation.lean#L26-L31

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_dc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesModPGenericOpen
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializes
import Definitions.hex_e8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverIntegralMatrixConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain GlobalTheory.LatChain.CrossOfRel
open GlobalTheory.FrameGlue.ModPTest
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.LatChain.CrossOfRel.j_below_mem (V : Cover Y) {v : HeightOneSpectrum (𝓞 F)} (e : TrueGeo.Ext v) (z : Sp (AlgebraicClosure F) ⟶ V.G)
    (yt : Sp e.O ⟶ V.X) (h : spMap e.O.subtype ≫ yt = z ≫ V.j) {U' : V.X.Opens} (hU : ⊤ ≤ yt ⁻¹ᵁ U') :
    V.j (below z) ∈ U' := by sorry
