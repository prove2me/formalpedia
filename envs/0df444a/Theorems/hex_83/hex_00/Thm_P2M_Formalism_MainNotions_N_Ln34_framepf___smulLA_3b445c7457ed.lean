-- Prove2me | Theorems.hex_83.hex_00.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___smulLA_3b445c7457ed
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf___smulLA_3b445c7457ed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:24:47.974797+00:00
-- url     : https://prove2.me/theorems/8300630c-976d-5fee-9c0b-7ee736a42be9
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf   smul LA 3b445c7457ed: P2 M Formalism Main Notions N Ln34 framepf   smul LA 3b445c7457ed
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf   smul LA 3b445c7457ed construction uses the P2 M Formalism Main Notions N Ln34 framepf   smul LA 3b445c7457ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L140-L147

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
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
variable {T : LocLat G Qp LL O} (π' : LetA O n) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_framepf___smulLA_3b445c7457ed {T' : LocLat G Qp LL O} (Ψ : W.EE ⊗[O] LcQ W T π' c →ₗ[W.EE] W.DD T')
    (b : LetA O n) (t : LA W T π' c) : Ψ (smulLA W T π' c b t) = b • Ψ t := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_Ψ_smulLA» := P2M_Formalism_MainNotions_N_Ln34_framepf___smulLA_3b445c7457ed
