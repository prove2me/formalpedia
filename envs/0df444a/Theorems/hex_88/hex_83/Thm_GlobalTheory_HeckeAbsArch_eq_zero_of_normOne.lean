-- Prove2me | Theorems.hex_88.hex_83.Thm_GlobalTheory_HeckeAbsArch_eq_zero_of_normOne
-- name    : GlobalTheory.HeckeAbsArch.eq_zero_of_normOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:07:22.295851+00:00
-- url     : https://prove2.me/theorems/888361de-f8f2-5ca3-8019-439250fbeff1
-- title:
--   Hecke Abs Arch: eq zero of norm One
-- statement:
--   The Hecke Abs Arch construction uses the eq zero of norm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToIdeleESymm.lean#L84-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousToIdeleESymm.lean#L84-L110

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeAbsArch
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeAbsArch.eq_zero_of_normOne (g : (AF F ⊗[F] E)ˣ → ℝ) (hg : Continuous g) (hmul : ∀ a b, g (a * b) = g a + g b)
    (hprin : ∀ e : Eˣ, g (Units.map (inclR (F := F) (AF F)).toMonoidHom e) = 0) (y : (AF F ⊗[F] E)ˣ)
    (hy : toIdeleE y ∈ IdeleGroup.normOneSubgroup E) : g y = 0 := by sorry
