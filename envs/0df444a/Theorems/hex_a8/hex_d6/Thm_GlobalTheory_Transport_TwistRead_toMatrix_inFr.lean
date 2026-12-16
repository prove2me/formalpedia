-- Prove2me | Theorems.hex_a8.hex_d6.Thm_GlobalTheory_Transport_TwistRead_toMatrix_inFr
-- name    : GlobalTheory.Transport.TwistRead.toMatrix_inFr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:00:16.940993+00:00
-- url     : https://prove2.me/theorems/a8d69575-d985-5dd5-aba1-5600906829fe
-- title:
--   Twist Read: to Matrix in Fr
-- statement:
--   The Twist Read construction uses the to Matrix in Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistPrimeCongruentMapsFrameReadingsBound.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistPrimeCongruentMapsFrameReadingsBound.lean#L19-L22

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Definitions.hex_91.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeCongruentMapsFrameReadingsBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.TwistRead
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open GlobalTheory.Transport.LevelDatum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : Formalism.BasicNotions.CMData F E}
  {a b : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
omit [NumberField E] [StarRing E]

theorem GlobalTheory.Transport.TwistRead.toMatrix_inFr (f : Sp E a ≃ₗ[E] Sp E a) (f' : Sp E b ≃ₗ[E] Sp E b) (x : HomE E a b) :
    LinearMap.toMatrix' f'.toLinearMap * LinearMap.toMatrix' (inFr f f' x) = LinearMap.toMatrix' x * LinearMap.toMatrix' f.toLinearMap := by sorry
