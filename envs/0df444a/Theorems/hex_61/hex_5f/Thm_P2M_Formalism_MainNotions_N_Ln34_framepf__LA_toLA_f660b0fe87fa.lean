-- Prove2me | Theorems.hex_61.hex_5f.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__LA_toLA_f660b0fe87fa
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__LA_toLA_f660b0fe87fa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:57.802137+00:00
-- url     : https://prove2.me/theorems/615fbdf2-4cad-5dd0-8e58-45bc1f62c586
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  LA to LA f660b0fe87fa: P2 M Formalism Main Notions N Ln34 framepf  LA to LA f660b0fe87fa
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  LA to LA f660b0fe87fa construction uses the P2 M Formalism Main Notions N Ln34 framepf  LA to LA f660b0fe87fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L173-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L173-L184

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T : LocLat G Qp LL O} (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__LA_toLA_f660b0fe87fa {x : LA W T π' c} (hx : x ∈ LinearMap.range (toLA W T π' c ⊤)) :
    γLA W T π' c x ∈ LinearMap.range (toLA W T π' c ⊤) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_γLA_toLA» := P2M_Formalism_MainNotions_N_Ln34_framepf__LA_toLA_f660b0fe87fa
