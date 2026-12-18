-- Prove2me | Theorems.hex_87.hex_7e.Thm_GlobalTheory_TrivFlag_locFlag_rootSym
-- name    : GlobalTheory.TrivFlag.locFlag_rootSym
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:36:23.803331+00:00
-- url     : https://prove2.me/theorems/877e5130-1567-5bba-9b59-075bbdf0551c
-- title:
--   Triv Flag: loc Flag root Sym
-- statement:
--   The Triv Flag construction uses the loc Flag root Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFlagRootSymbolsPrime.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFlagRootSymbolsPrime.lean#L18-L19

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_c8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFrames
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFramesGiveFlagStatement
import Definitions.hex_8a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymbolLocalFrames
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlagRootSymbolsPrime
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
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open GlobalTheory GlobalTheory.TrivFlag

theorem GlobalTheory.TrivFlag.locFlag_rootSym : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (c : s.Comp) (hm : Mets (Φ.C c) (cxSt D.what₂.LL)) (p : ℕ), p.Prime → ∀ (a : ℕ → Bool), a p = true → ∀ (R : Option ℝ) (τ : D.what₂.Tau), LocFlag (fun i : Fin N => adlOf (Φ.C c) hm (rootSym S.Dw a R (DV.tauEmb D τ) i)) p := by sorry
