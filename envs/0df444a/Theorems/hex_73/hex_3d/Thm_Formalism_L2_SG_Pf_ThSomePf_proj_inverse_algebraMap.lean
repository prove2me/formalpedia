-- Prove2me | Theorems.hex_73.hex_3d.Thm_Formalism_L2_SG_Pf_ThSomePf_proj_inverse_algebraMap
-- name    : Formalism.L2.SG.Pf.ThSomePf.proj_inverse_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:08:18.768493+00:00
-- url     : https://prove2.me/theorems/733d5001-0960-5ffb-af22-45108532c39c
-- title:
--   Th Some Pf: proj inverse algebra Map
-- statement:
--   The Th Some Pf construction uses the proj inverse algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L321-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L321-L327

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThSomePf
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem Formalism.L2.SG.Pf.ThSomePf.proj_inverse_algebraMap {Fp K : Type} [Field Fp] [CommRing K] [Algebra Fp K] [Nontrivial K] (e : K ≃ₐ[Fp] Fp × Fp)
    (q : Fp) (hq : q ≠ 0) : p1 e (Ring.inverse (algebraMap Fp K q)) = q⁻¹ ∧ p2 e (Ring.inverse (algebraMap Fp K q)) = q⁻¹ := by sorry
