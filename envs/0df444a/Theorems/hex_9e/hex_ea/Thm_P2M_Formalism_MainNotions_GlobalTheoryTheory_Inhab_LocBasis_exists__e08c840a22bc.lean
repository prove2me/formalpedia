-- Prove2me | Theorems.hex_9e.hex_ea.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_Inhab_LocBasis_exists__e08c840a22bc
-- name    : P2M_Formalism_MainNotions_GlobalTheoryTheory_Inhab_LocBasis_exists__e08c840a22bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:23.460756+00:00
-- url     : https://prove2.me/theorems/9eea270c-0b67-5375-90f4-b71a80fa16d5
-- title:
--   P2 M Formalism Main Notions Global Theory Theory Inhab Loc Basis exists  e08c840a22bc: P2 M Formalism Main Notions Global Theory Theory Inhab Loc Basis exists  e08c840a22bc
-- statement:
--   The P2 M Formalism Main Notions Global Theory Theory Inhab Loc Basis exists  e08c840a22bc construction uses the P2 M Formalism Main Notions Global Theory Theory Inhab Loc Basis exists  e08c840a22bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardIntegralLatticeExists.lean#L1073-L1075
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardIntegralLatticeExists.lean#L1073-L1075

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_GlobalTheoryTheory_Inhab_LocBasis_exists__e08c840a22bc (D : D7) (w : D.what₂.places.Pl) (Q : HLat D.what₂.LL) (hQ : Q.Good) {n : ℕ}
    (e : Q.ι ≃ Fin n) : ∃ γ : Matrix (Fin n) (Fin n) D.what₂.LL, LocBasis D w Q e γ := by sorry

alias «Formalism».«MainNotions».«GlobalTheoryTheory».«Inhab».«LocBasis_exists'» := P2M_Formalism_MainNotions_GlobalTheoryTheory_Inhab_LocBasis_exists__e08c840a22bc
