-- Prove2me | Theorems.hex_d3.hex_d4.Thm_P2M_Formalism_MainNotions_N_Ln34_MLD_R_smul__42b6663ef192
-- name    : P2M_Formalism_MainNotions_N_Ln34_MLD_R_smul__42b6663ef192
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:49.996166+00:00
-- url     : https://prove2.me/theorems/d3d40b59-485f-504c-a34f-abbe69e7ed27
-- title:
--   P2 M Formalism Main Notions N Ln34 MLD R smul  42b6663ef192: P2 M Formalism Main Notions N Ln34 MLD R smul  42b6663ef192
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MLD R smul  42b6663ef192 construction uses the P2 M Formalism Main Notions N Ln34 MLD R smul  42b6663ef192 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfD.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfD.lean#L91-L103

import Definitions.hex_5c.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfC
import Definitions.hex_75.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_MLD_R_smul__42b6663ef192 {b : LetA O n} (hb : b ∈ W.AΔ) {r : LA W T π' c}
    (hr : r ∈ LinearMap.range (toLA W T π' c ⊤)) :
    smulLA W T π' c b r ∈ LinearMap.range (toLA W T π' c ⊤) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MLD».«R_smul'» := P2M_Formalism_MainNotions_N_Ln34_MLD_R_smul__42b6663ef192
