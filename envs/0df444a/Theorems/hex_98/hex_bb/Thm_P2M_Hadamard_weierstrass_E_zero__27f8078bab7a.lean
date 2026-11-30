-- Prove2me | Theorems.hex_98.hex_bb.Thm_P2M_Hadamard_weierstrass_E_zero__27f8078bab7a
-- name    : P2M_Hadamard_weierstrass_E_zero__27f8078bab7a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:46.104744+00:00
-- url     : https://prove2.me/theorems/98bb3f1c-77ad-4823-a6bf-fdbab8e61037
-- title:
--   P2 M Hadamard weierstrass E zero  27f8078bab7a: P2 M Hadamard weierstrass E zero  27f8078bab7a
-- statement:
--   For genus 0, the Weierstrass elementary factor is just (1 - w).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Theorem.lean#L21-L21
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Theorem.lean#L21-L21

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
set_option autoImplicit false
open Filter Topology Set Metric
open Hadamard

theorem P2M_Hadamard_weierstrass_E_zero__27f8078bab7a (w : ℂ) : weierstrass_E 0 w = 1 - w := by sorry

alias «Hadamard».«weierstrass_E_zero'» := P2M_Hadamard_weierstrass_E_zero__27f8078bab7a
