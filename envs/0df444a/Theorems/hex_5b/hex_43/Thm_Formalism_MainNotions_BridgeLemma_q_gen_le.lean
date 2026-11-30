-- Prove2me | Theorems.hex_5b.hex_43.Thm_Formalism_MainNotions_BridgeLemma_q_gen_le
-- name    : Formalism.MainNotions.BridgeLemma.q_gen_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:35.210978+00:00
-- url     : https://prove2.me/theorems/5b4371a5-3e10-56cc-8aaf-c4a58e7605c7
-- title:
--   Bridge Lemma: q gen le
-- statement:
--   The Bridge Lemma construction uses the q gen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L223-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean#L223-L308

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}

theorem Formalism.MainNotions.BridgeLemma.q_gen_le {cL CE : ℝ} (hH : FrobeniusProjectedBounds.Hyp D large₂ C' Cl Cg cb Cu cT CT C0)
    (h2 : FrobeniusProjectedBounds.adm2 D large₂ C' Cl Cg cb Cu cT CT C0) (h4 : FrobeniusProjectedBounds.ArchimedeanSignatureMatching D large₂ C' Cl Cg cb Cu cT CT C0 cL)
    (h6 : FrobeniusProjectedBounds.adm6 D large₂ C' Cl Cg cb Cu cT CT C0 CE) (ha : FrobeniusProjectedBounds.Conclusion1 D large₂ X C' Cl Cg cb Cu cT CT C0)
    (u : D.what₂.Word) :
    hsNormSq (KOf D.s u u (famG D.s)) ≤ f3G D *
      (Real.exp (-(cL * FrobeniusProjectedBounds.kR D * FrobeniusProjectedBounds.fR D * Real.log (FrobeniusProjectedBounds.kR D))) * (FrobeniusProjectedBounds.du D u * FrobeniusProjectedBounds.du D u) / FrobeniusProjectedBounds.Dst D +
        Real.exp (CE * FrobeniusProjectedBounds.mR D ^ 5 * FrobeniusProjectedBounds.fR D * large₂.sc.L) * FrobeniusProjectedBounds.du D u ^ 2 / FrobeniusProjectedBounds.Dst D) := by sorry
