-- Prove2me | Theorems.hex_8f.hex_a7.Thm_P2M_PI_VolStabS_IdxLW_crd_smul__6981d028e4f8
-- name    : P2M_PI_VolStabS_IdxLW_crd_smul__6981d028e4f8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:59.927337+00:00
-- url     : https://prove2.me/theorems/8fa7ce32-8fbd-55ce-a040-a8fe73e2ed92
-- title:
--   P2 M PI Vol Stab S Idx LW crd smul  6981d028e4f8: P2 M PI Vol Stab S Idx LW crd smul  6981d028e4f8
-- statement:
--   The P2 M PI Vol Stab S Idx LW crd smul  6981d028e4f8 construction uses the P2 M PI Vol Stab S Idx LW crd smul  6981d028e4f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHIL.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHIL.lean#L49-L52

import Mathlib
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_da.hex_a0.Def_ReciprocityTheory_ResidueCardinality_ArtinOntoB
import Definitions.hex_09.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHIL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.IdxLW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsLocalRing
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {E : Type} [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E) (a M : ℕ)

theorem P2M_PI_VolStabS_IdxLW_crd_smul__6981d028e4f8 (s : Fv F v) (y : Fv F v ⊗[F] E) (k : Fin d) :
    (Algebra.TensorProduct.basis (Fv F v) b).repr (s • y) k =
      s * (Algebra.TensorProduct.basis (Fv F v) b).repr y k := by sorry

alias «PI».«VolStabS».«IdxLW».«crd_smul'» := P2M_PI_VolStabS_IdxLW_crd_smul__6981d028e4f8
