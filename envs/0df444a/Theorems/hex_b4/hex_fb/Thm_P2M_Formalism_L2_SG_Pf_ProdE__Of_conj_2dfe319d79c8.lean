-- Prove2me | Theorems.hex_b4.hex_fb.Thm_P2M_Formalism_L2_SG_Pf_ProdE__Of_conj_2dfe319d79c8
-- name    : P2M_Formalism_L2_SG_Pf_ProdE__Of_conj_2dfe319d79c8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:30.930208+00:00
-- url     : https://prove2.me/theorems/b4fb597c-0ebc-5f74-9364-bce0984f2745
-- title:
--   P2 M Formalism L2 SG Pf Prod E  Of conj 2dfe319d79c8: P2 M Formalism L2 SG Pf Prod E  Of conj 2dfe319d79c8
-- statement:
--   The P2 M Formalism L2 SG Pf Prod E  Of conj 2dfe319d79c8 construction uses the P2 M Formalism L2 SG Pf Prod E  Of conj 2dfe319d79c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEOf.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEOf.lean#L69-L71

import Mathlib
import Definitions.hex_01.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdECut
import Definitions.hex_fa.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEOf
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdE
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))

theorem P2M_Formalism_L2_SG_Pf_ProdE__Of_conj_2dfe319d79c8 {p : PlF D} (hA : Agree δ M p) (L U g b : Formalism.L2.SG.PairVal.MatR D) :
    ρOf δ M p (L * g * L⁻¹) (U⁻¹ * b * U) = ρOf δ M p L⁻¹ U⁻¹ * ρOf δ M p g b * ρOf δ M p L U := by sorry

alias «Formalism».«L2».«SG».«Pf».«ProdE».«ρOf_conj» := P2M_Formalism_L2_SG_Pf_ProdE__Of_conj_2dfe319d79c8
