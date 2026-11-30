-- Prove2me | Theorems.hex_b3.hex_95.Thm_GlobalTheory_TamOne_IdealLoc_incl_smul_mem_latLoc
-- name    : GlobalTheory.TamOne.IdealLoc.incl_smul_mem_latLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:41.123138+00:00
-- url     : https://prove2.me/theorems/b395c3b8-6bf2-5342-8870-d1bacd77ab8a
-- title:
--   Ideal Loc: incl smul mem lat Loc
-- statement:
--   The Ideal Loc construction uses the incl smul mem lat Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L25-L33

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IdealLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.TamOne.IdealLoc.incl_smul_mem_latLoc (L : Submodule (𝓞 E) (Fin n → E)) (𝔞 : Ideal (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    {s : 𝓞 E} (hs : s ∈ 𝔞) {w : Fin n → Fv F v ⊗[F] E} (hw : w ∈ latLoc F L v) :
    intLocIncl (E := E) v s • w ∈ latLoc F (𝔞 • L) v := by sorry
