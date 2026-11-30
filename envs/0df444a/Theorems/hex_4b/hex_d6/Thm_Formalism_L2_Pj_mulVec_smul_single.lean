-- Prove2me | Theorems.hex_4b.hex_d6.Thm_Formalism_L2_Pj_mulVec_smul_single
-- name    : Formalism.L2.Pj.mulVec_smul_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:58.438817+00:00
-- url     : https://prove2.me/theorems/4bd69b6b-a5e1-5e15-b04a-f8fbacba882c
-- title:
--   Pj: mul Vec smul single
-- statement:
--   The Pj construction uses the mul Vec smul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifFrDet.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifFrDet.lean#L52-L54

import Definitions.hex_27.hex_b4.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGam
import Definitions.hex_88.hex_33.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifFrDet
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.mulVec_smul_single (A : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) (b a : Fin r) :
    (A *ᵥ (s • (Pi.single b 1 : Fin r → ℂ))) a = s * A a b := by sorry
