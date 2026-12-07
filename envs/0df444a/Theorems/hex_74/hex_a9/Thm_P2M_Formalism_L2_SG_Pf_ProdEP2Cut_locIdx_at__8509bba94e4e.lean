-- Prove2me | Theorems.hex_74.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_ProdEP2Cut_locIdx_at__8509bba94e4e
-- name    : P2M_Formalism_L2_SG_Pf_ProdEP2Cut_locIdx_at__8509bba94e4e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:34.709583+00:00
-- url     : https://prove2.me/theorems/74a93bed-b223-5126-8c5d-1693426b6c6b
-- title:
--   P2 M Formalism L2 SG Pf Prod EP2 Cut loc Idx at  8509bba94e4e: P2 M Formalism L2 SG Pf Prod EP2 Cut loc Idx at  8509bba94e4e
-- statement:
--   The P2 M Formalism L2 SG Pf Prod EP2 Cut loc Idx at  8509bba94e4e construction uses the P2 M Formalism L2 SG Pf Prod EP2 Cut loc Idx at  8509bba94e4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjOfUnimod.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjOfUnimod.lean#L34-L46

import Mathlib
import Definitions.hex_82.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ConjSecondFactor
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}

theorem P2M_Formalism_L2_SG_Pf_ProdEP2Cut_locIdx_at__8509bba94e4e (w : Point D.host.E (D.R.rS + 1)) (hA : Agree δ M p) (L U : Formalism.L2.SG.PairVal.MatR D)
    (hL : IsLoUni L) (hU : IsUpUni U) (v : ℝ) (hN : CountAt M δ u u' w hA L U hL hU v)
    (hO : UnimodAt M δ u u' (p := p) w) :
    IdxRatio (AP M δ u u' w p) (CPL M δ u u' w hA L U hL hU) = v := by sorry

alias «Formalism».«L2».«SG».«Pf».«ProdEP2Cut».«locIdx_at'» := P2M_Formalism_L2_SG_Pf_ProdEP2Cut_locIdx_at__8509bba94e4e
