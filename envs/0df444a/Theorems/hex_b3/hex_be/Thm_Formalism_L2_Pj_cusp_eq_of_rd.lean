-- Prove2me | Theorems.hex_b3.hex_be.Thm_Formalism_L2_Pj_cusp_eq_of_rd
-- name    : Formalism.L2.Pj.cusp_eq_of_rd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:33.988567+00:00
-- url     : https://prove2.me/theorems/b3bebbd6-06c9-57a1-90e4-1ec97528dd81
-- title:
--   Pj: cusp eq of rd
-- statement:
--   The Pj construction uses the cusp eq of rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/InvProofs.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/InvProofs.lean#L61-L68

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.cusp_eq_of_rd (hR : RdUIndep D) (Q : Par D) (j : ℕ) (U U' : ∀ σ : Q.c.F →+* ℂ, Unf (Q.Xo j) Q.c σ D.R.r)
    (hU : ∀ σ, GoodEmb Q.c σ → IsUnf (U σ)) (hU' : ∀ σ, GoodEmb Q.c σ → IsUnf (U' σ))
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hdom : Dom a n) :
    cusp (Q.Xo j) Q.c U a n = cusp (Q.Xo j) Q.c U' a n := by sorry
