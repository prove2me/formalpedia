-- Prove2me | Theorems.hex_d4.hex_ef.Thm_GlobalTheory_T_hom_norm_sq_eq_infinite_sq
-- name    : GlobalTheory.T.hom_norm_sq_eq_infinite_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:56:25.841954+00:00
-- url     : https://prove2.me/theorems/d4efde7b-df87-5600-9ef3-719e28c18df7
-- title:
--   T: hom norm sq eq infinite sq
-- statement:
--   The T construction uses the hom norm sq eq infinite sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSq
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_be.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSqStatement
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hom_norm_sq_eq_infinite_sq : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (x : ToroidalCompactificationData s) (k : s.Comp) (Z : Comp s.Xo κ.c), Over Φ k Z → ∀ (la : AllWt.Weight S.Dw), ∀ g ∈ cuspOn (unf s) Z (wtOf S.Dw la 0), ∀ σ : κ.c.F →+* ℂ, GoodEmb κ.c σ → ∀ z ∈ framesOn (unf s σ) Z, ∃ (σ' : D.what₂.LL →+* ℂ) (y : Pts (Φ.C k).Y σ'), y ∈ offBd Φ k σ' ∧ homN (unf s σ) (xiR D) (wtOf S.Dw la 0) g z ^ 2 = infSq Φ k x la σ' ((Φ.C k).val g) y := by sorry
