-- Prove2me | Theorems.hex_97.hex_9e.Thm_CKKSPrecision_FourierUnits_log_index_real_units
-- name    : CKKSPrecision.FourierUnits.log_index_real_units
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:17:14.247855+00:00
-- url     : https://prove2.me/theorems/979efe08-1fb0-5ea7-8fb1-7cfed35a5203
-- title:
--   Passage from logarithmic lattices to real units at prime-power conductor
-- statement:
--   For every prime-power conductor greater than two and every nonempty selection of logarithmic coordinates, the relative index of the circular logarithmic lattice in the unit logarithmic lattice equals the index of the real circular units in the real units. The real units are mapped from the ring of integers into the cyclotomic field.
-- source:
--   Cramer, Ducas, Peikert and Regev, “Recovering Short Generators of Principal Ideals in Cyclotomic Rings”, Appendix A, proof of Theorem 2.8. https://web.eecs.umich.edu/~cpeikert/pubs/logunit.pdf#page=22

import Definitions.hex_fb.hex_c9.Def_CKKSPrecision_FourierUnits_arithmetic_model

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits

open scoped NumberField

theorem log_index_real_units (m : ℕ+) (hm : 2 < (m : ℕ)) (hp : IsPrimePow (m : ℕ))
    (S : Finset ℕ) (hS : S.Nonempty) :
    let Eplus := (NumberField.IsCMField.realUnits (K m)).map
      (Units.map (algebraMap (𝓞 (K m)) (K m)).toMonoidHom)
    (circularLattice m S).relIndex (unitLattice m S) =
      ((cyclotomicUnits m) ⊓ Eplus).relIndex Eplus := by sorry

end CKKSPrecision.FourierUnits
