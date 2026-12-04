-- Prove2me | Theorems.hex_51.hex_2c.Thm_Formalism_L2_Ker_evY_mixed
-- name    : Formalism.L2.Ker.evY_mixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:59:38.275523+00:00
-- url     : https://prove2.me/theorems/512c1ffc-3cad-5eef-9dbe-f4a00c51a487
-- title:
--   Ker: ev Y mixed
-- statement:
--   The Ker construction uses the ev Y mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L672-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L672-L686

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.evY_mixed (cD : ι → ℂ) (y' : ι × Fin b × Fin b → ℂ) (p : (ι × Fin b × Fin b) →₀ ℕ) (q : DVar ι a b →₀ ℕ) :
    evY cD y' (monomial (p.mapDomain Sum.inl + q.mapDomain Sum.inr) 1) =
      monomial q ((p.prod fun v n => y' v ^ n) * (q.prod fun k n => cD k.1 ^ n)) := by sorry
