-- Prove2me | Theorems.hex_d3.hex_60.Thm_GlobalTheory_T_root_symbol_local_frames
-- name    : GlobalTheory.T.root_symbol_local_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:33:11.545122+00:00
-- url     : https://prove2.me/theorems/d3600ff7-6490-5d89-98c1-df52afd28fda
-- title:
--   T: root symbol local frames
-- statement:
--   The T construction uses the root symbol local frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSymbolLocalFrames.lean#L92-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSymbolLocalFrames.lean#L92-L108

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_c8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFrames
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExistsStatement
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_d4.hex_f6.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagComponentTrueModel
import Definitions.hex_e9.hex_71.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericPointOfCoverLifts
import Definitions.hex_83.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalSchemePAdicReduction
import Definitions.hex_08.hex_c8.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericCoverPointModel
import Definitions.hex_2e.hex_72.Def_Development_AutomorphicArithmetic_DivisorFrames_ConjugateEmbeddingsCutAndDual
import Definitions.hex_0f.hex_af.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalFramesOverCover
import Definitions.hex_3a.hex_21.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagComponentEigenFrame
import Definitions.hex_f6.hex_ff.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagComponentEigenCoordinates
import Definitions.hex_e2.hex_a4.Def_Development_AutomorphicArithmetic_DivisorFrames_ChartMinorsValuationBound
import Definitions.hex_be.hex_ac.Def_Development_AutomorphicArithmetic_DivisorFrames_AffineOpenTangentCombinations
import Definitions.hex_c8.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightChartsCoverPowerTangents
import Definitions.hex_60.hex_07.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightChartsTwoFamilies
import Definitions.hex_bb.hex_66.Def_Development_AutomorphicArithmetic_DivisorFrames_PairDataLocalFrames
import Definitions.hex_8a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymbolLocalFrames
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option autoImplicit false

theorem GlobalTheory.T.root_symbol_local_frames : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (c : s.Comp) (hm : Mets (Φ.C c) (cxSt D.what₂.LL)) (p : ℕ), p.Prime → ∀ (a : ℕ → Bool), a p = true → ∀ (R : Option ℝ) (τ : D.what₂.Tau), LocFrames (fun i : Fin N => adlOf (Φ.C c) hm (rootSym S.Dw a R (DV.tauEmb D τ) i)) p := by sorry
