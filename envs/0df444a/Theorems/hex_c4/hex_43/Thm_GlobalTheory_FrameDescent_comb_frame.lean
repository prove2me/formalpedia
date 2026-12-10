-- Prove2me | Theorems.hex_c4.hex_43.Thm_GlobalTheory_FrameDescent_comb_frame
-- name    : GlobalTheory.FrameDescent.comb_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T05:16:03.09248+00:00
-- url     : https://prove2.me/theorems/c44371a5-ec70-5135-8d57-75fae81535cf
-- title:
--   Frame Descent: comb frame
-- statement:
--   The Frame Descent construction uses the comb frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameDescendsSubfield.lean#L38-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameDescendsSubfield.lean#L38-L66

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnitStatement
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDescendsSubfield
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_FlagMod_initSpan_le_of_tri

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (tanPull initSpan initSpan_le_of_tri)
open GlobalTheory GlobalTheory.FrameDescent
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N] {m : ℕ}

theorem GlobalTheory.FrameDescent.comb_frame {V : Fin m → N} {P : Matrix (Fin m) (Fin m) K} (hP : IsUnit P) (hV : LinearIndependent K V) :
    LinearIndependent K (fun i => ∑ j, P i j • V j) ∧
      Submodule.span K (Set.range fun i => ∑ j, P i j • V j) = Submodule.span K (Set.range V) := by sorry
