-- Prove2me | Theorems.hex_be.hex_20.Thm_P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_mem_Z1D__c6b1516cfe39
-- name    : P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_mem_Z1D__c6b1516cfe39
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:43.644693+00:00
-- url     : https://prove2.me/theorems/be20f34f-afb9-5786-b006-b847f803e605
-- title:
--   P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf mem Z1 D  c6b1516cfe39: P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf mem Z1 D  c6b1516cfe39
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf mem Z1 D  c6b1516cfe39 construction uses the P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf mem Z1 D  c6b1516cfe39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L44-L51

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_mem_Z1D__c6b1516cfe39 {T : LocLat G Qp LL O} (y z : W.DD T) (hy : ∀ δ ∈ W.DelF, W.γD T δ y = y)
    (hz : ∀ δ ∈ W.DelF, W.γD T δ z = z) (h : W.γD T W.gamK y - y = W.φD T z - z) :
    (y, z) ∈ W.wachCocyclesDelta T := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UnivLinkPf».«univLinkPf_mem_Z1DΔ» := P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_mem_Z1D__c6b1516cfe39
