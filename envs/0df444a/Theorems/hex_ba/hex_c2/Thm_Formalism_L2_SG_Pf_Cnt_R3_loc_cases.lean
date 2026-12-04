-- Prove2me | Theorems.hex_ba.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_cases
-- name    : Formalism.L2.SG.Pf.Cnt.R3.loc_cases
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:50:29.162387+00:00
-- url     : https://prove2.me/theorems/bac24087-fd33-547e-98c7-e9c02c7e3f24
-- title:
--   R3: loc cases
-- statement:
--   The R3 construction uses the loc cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L141-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CoeffOfSpan.lean#L141-L153

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB

theorem Formalism.L2.SG.Pf.Cnt.R3.loc_cases {v : (VS D).V} (hv : v ∈ BB D F0 F') (P : HeightOneSpectrum (𝓞 D.host.E)) :
    ((((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) → ∃ s : 𝓞 D.host.E, s ∉ P.asIdeal ∧ s • v ∈ MMg D F0 F') ∧
    ((((gS D : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) → ∃ s : 𝓞 D.host.E, s ∉ P.asIdeal ∧ s • v ∈ UUS D F0 F') := by sorry
