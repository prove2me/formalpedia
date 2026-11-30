-- Prove2me | Theorems.hex_9a.hex_6d.Thm_P2M_Formalism_MainNotions_N_Ln34_MLH__LA_smulLA_2371b55a72ea
-- name    : P2M_Formalism_MainNotions_N_Ln34_MLH__LA_smulLA_2371b55a72ea
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:57.265467+00:00
-- url     : https://prove2.me/theorems/9a6d4e0c-8ded-5746-ab7e-b89abccf3319
-- title:
--   P2 M Formalism Main Notions N Ln34 MLH  LA smul LA 2371b55a72ea: P2 M Formalism Main Notions N Ln34 MLH  LA smul LA 2371b55a72ea
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MLH  LA smul LA 2371b55a72ea construction uses the P2 M Formalism Main Notions N Ln34 MLH  LA smul LA 2371b55a72ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfH.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelLPfH.lean#L21-L30

import Definitions.hex_97.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfG
import Definitions.hex_25.hex_3b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfH
import Theorems.hex_e2.hex_8b.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__LA_smulLA_52279c5738eb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLH
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_MLH__LA_smulLA_2371b55a72ea (b : LetA O n) (z : LA W T π' c) :
    γLA W T π' c (smulLA W T π' c b z) = smulLA W T π' c (W.γA W.gamK b) (γLA W T π' c z) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MLH».«γLA_smulLA» := P2M_Formalism_MainNotions_N_Ln34_MLH__LA_smulLA_2371b55a72ea
