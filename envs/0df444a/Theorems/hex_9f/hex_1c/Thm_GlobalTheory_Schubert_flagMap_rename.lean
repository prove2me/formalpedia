-- Prove2me | Theorems.hex_9f.hex_1c.Thm_GlobalTheory_Schubert_flagMap_rename
-- name    : GlobalTheory.Schubert.flagMap_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:39:28.162974+00:00
-- url     : https://prove2.me/theorems/9f1c384d-6599-5523-8e95-46ffcc2b3f38
-- title:
--   Schubert: flag Map rename
-- statement:
--   The Schubert construction uses the flag Map rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegFlFlagMapRenamePerm.lean#L113-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegFlFlagMapRenamePerm.lean#L113-L129

import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Schubert.flagMap_rename {H : Host E} (Dw : Datum H) (w : ∀ τ, Equiv.Perm (Fin (Dw.mult τ)))
    (Q : MvPolynomial (GlobalTheory.GoodMetric.Root Dw.mult) ℝ) :
    flagMap Dw (rename (fun x : GlobalTheory.GoodMetric.Root Dw.mult =>
        (⟨x.1, w x.1 x.2⟩ : GlobalTheory.GoodMetric.Root Dw.mult)) Q) =
      rename (fun x : GlobalTheory.AllWt.Psi H × Fin (Dw.p + Dw.q) => (x.1, flagPerm Dw w x.1 x.2)) (flagMap Dw Q) := by sorry
