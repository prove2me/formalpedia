-- Prove2me | Theorems.hex_68.hex_2c.Thm_Formalism_MainNotions_DIV_HookProducts_HookProductBasics_hh_of_inputs
-- name    : Formalism.MainNotions.DIV.HookProducts.HookProductBasics.hh_of_inputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:44.069336+00:00
-- url     : https://prove2.me/theorems/682cbe6a-3b76-5808-b1a0-cdea46bb0592
-- title:
--   Hook Product Basics: hh of inputs
-- statement:
--   The Hook Product Basics construction uses the hh of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HhOfInputs.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HhOfInputs.lean#L11-L23

import Definitions.hex_79.hex_ba.Def_Formalism_SharpRestriction_Divisibility_HookProducts_GaugeFormBoundOfUniformSize
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.HookProductBasics
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.HookProducts.HookProductBasics.hh_of_inputs {eps : ℝ} (Fm : FamP eps) (CH crystallineComparison : ℝ) (Eb CF0 : List ℝ → ℝ)
    (hL : Fm.Large (Formalism.MainNotions.DIV.Proofs.thrHH Eb Formalism.MainNotions.DIV.HookProducts.Row4C.EcHH CF0) CH)
    (h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) (hTu : TuSize Fm) (hNF : NuFullF Fm) (hrk : J.MuRank Fm)
    (lG : LinkG Fm) (lMu : LinkMu Fm) (c2 : LocalQuadraticParts.ComplementTwoFamily Fm)
    (hb : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) u,
      (((Fm.D x i).fm u).lat 0).muMax ≤ (Fm.L x i).sc.x ^ Eb Fm.cOut * (Fm.L x i).sc.b)
    (he : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (_ : Fm.x1 < x) (i : Fm.Ix x),
      (Fm.D x i).div.RR.muMax + DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e)) ≤
        (Fm.L x i).sc.x ^ CF0 Fm.cOut * (Fm.L x i).sc.b) :
    LocalQuadraticParts.FrameNumberBoundFamily Fm Fm.Csz CH := by sorry
