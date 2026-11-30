-- Prove2me | Theorems.hex_c3.hex_a3.Thm_Formalism_L2_SG_Pf_modK_eq_of_assoc
-- name    : Formalism.L2.SG.Pf.modK_eq_of_assoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:40:45.470128+00:00
-- url     : https://prove2.me/theorems/c3a3c233-14a9-5e27-9fb2-6d01de788bf9
-- title:
--   Pf: mod K eq of assoc
-- statement:
--   The Pf construction uses the mod K eq of assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L388-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L388-L454

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.modK_eq_of_assoc (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (T T' : ℕ) (p : PlF D) {w w' : Point D.host.E (D.R.rS + 1)} (hk : kind w = kind w')
    (a b : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)) (ha : modPt δ T T' p w = some a) (hb : modPt δ T T' p w' = some b)
    (hab : IsUnit a.mat.det ∧ ∃ u : ((M p).R)ˣ, b.mat.det = a.mat.det * ((u : (M p).R) : (D.s.atP p).Ep)) :
    (M p).modK ((D.s.atP p).ιE (Dmin w (D.R.rS + 1))) = (M p).modK ((D.s.atP p).ιE (Dmin w' (D.R.rS + 1))) ∧
    (M p).modK ((D.s.atP p).ιE (Dmin w D.R.rS)) = (M p).modK ((D.s.atP p).ιE (Dmin w' D.R.rS)) := by sorry
