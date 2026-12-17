-- Prove2me | Theorems.hex_d2.hex_93.Thm_GlobalTheory_LatChain_exists_cover_gen_of_lc
-- name    : GlobalTheory.LatChain.exists_cover_gen_of_lc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:02:01.584476+00:00
-- url     : https://prove2.me/theorems/d2936cf3-8a20-59a3-9456-d56cfac1cddb
-- title:
--   Lat Chain: exists cover gen of lc
-- statement:
--   The Lat Chain construction uses the exists cover gen of lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverRegularisingFunctions.lean#L84-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverRegularisingFunctions.lean#L84-L165

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_7c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupEffectiveCartierCoverStatement
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctions
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain
open GlobalTheory.LatChain.Principal

theorem GlobalTheory.LatChain.exists_cover_gen_of_lc : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime →
    ∀ (κ σ : Type) [Fintype κ] [Fintype σ] (f : V.X → κ → σ → V.X.functionField), (∀ x, Ov p x →
      (∀ i s, RegAt x (f x i s)) ∧ (∀ i, ∃ (s : σ) (a : ℕ), f x i s ≠ 0 ∧ RegAt x ((p : V.X.functionField) ^ a / f x i s)) ∧
      ∀ᶠ z in 𝓝 x, Ov p z → ∀ i s, Lc (loc z) (f x i) (f z i s) ∧ Lc (loc z) (f z i) (f x i s)) →
    ∃ (V' : Cover Y) (π : V'.X ⟶ V.X) (hπ : π (genericPoint V'.X) ⤳ genericPoint V.X), π ≫ V.p = V'.p ∧ Lies V' V π ∧
      ∀ x, Ov p x → ∀ i, ∃ η, Gen (loc x) (fun s => SmallSec.fnMap π hπ (f (π x) i s)) η := by sorry
