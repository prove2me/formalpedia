-- Prove2me | Theorems.hex_67.hex_43.Thm_GlobalTheory_T_adapted_frame_partition_formula
-- name    : GlobalTheory.T.adapted_frame_partition_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:38:56.480617+00:00
-- url     : https://prove2.me/theorems/67438945-abeb-570b-8dd5-dcde344e896f
-- title:
--   T: adapted frame partition formula
-- statement:
--   The T construction uses the adapted frame partition formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFramePartitionFormulaStatement.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFramePartitionFormulaStatement.lean#L12-L23

import Mathlib
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormula
import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_da.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormulaStatement
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adapted_frame_partition_formula : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (R : ℝ) (Gm : ∀ σ', EigMet O.s.T.Z σ')
    (hmet : ∀ σ n, O.met.hm c (some R) σ n = (O.Φ.C c).met (Gm (embOf O.κ.e σ)) n)
    (w : GlobalTheory.ShFam.Pad.Sym D.host.E →₀ ℤ), GlobalTheory.ShFam.Pad.parOf w = some R → ∀ (σ : D.what₂.LL →+* ℂ) (y : Pts (O.var c) σ)
    (t : ∀ τ : D.host.E →+* ℂ, Fin (O.S.Dw.mult τ) → (O.var c).Fnˣ) (g : (O.Φ.C c).FrameAt y),
    (O.Φ.C c).Adapted y t g 1 →
    (Real.exp (-(2 * ((adlOf (O.Φ.C c) (O.met.hm c) w).n : ℕ) * (adlOf (O.Φ.C c) (O.met.hm c) w).ci (InfinitePlace.mk σ))) *
        (cxSt D.what₂.LL).pn (O.var c) σ (adlOf (O.Φ.C c) (O.met.hm c) w).D ((adlOf (O.Φ.C c) (O.met.hm c) w).m σ)
          ((cxSt D.what₂.LL).cx (O.var c) σ (genAt (adlOf (O.Φ.C c) (O.met.hm c) w).D (under y))) y) ^ 1 =
      ‖ratVal (genAt (adlOf (O.Φ.C c) (O.met.hm c) w).D (under y) *
          ((prodPow t (GlobalTheory.ShFam.Pad.expo O.S.Dw w) : (O.var c).Fnˣ) : (O.var c).Fn)) y‖ ^ 2 *
        (O.Φ.C c).genSq (Gm (embOf O.κ.e σ)) (GlobalTheory.ShFam.Pad.expo O.S.Dw w) g := by sorry
